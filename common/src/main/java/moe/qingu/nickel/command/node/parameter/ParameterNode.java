/*
 * Copyright 2025 QiguaiAAAA
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2025 QiguaiAAAA
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.command.node.parameter;

import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.exception.NickelScanEOFSignal;
import moe.qingu.nickel.command.argument.ArgumentTypeSource;
import moe.qingu.nickel.command.exception.syntax.NickelSyntaxException;
import moe.qingu.nickel.command.node.*;
import moe.qingu.nickel.command.node.functional.SplitNode;
import moe.qingu.nickel.command.utils.Decorator;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.neume.content.ParameterNeume;
import moe.qingu.nickel.reader.InputReader;
import moe.qingu.nickel.command.suggestor.Suggestion;
import moe.qingu.nickel.command.suggestor.Suggestor;
import moe.qingu.nickel.text.builder.TextBuilder;
import moe.qingu.nickel.text.style.HoverEvents;
import moe.qingu.nickel.command.context.ExecuteContext;
import moe.qingu.nickel.command.context.SuggestContext;
import moe.qingu.nickel.command.exception.NickelCommandException;
import moe.qingu.nickel.command.branch.CommandBranch;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.lang.reflect.Type;
import java.util.Collections;
import java.util.Objects;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static moe.qingu.nickel.text.Texts.translation;

/**
 * 参数节点是一种也只能是一种一元节点
 * @author QGMoe
 */
public abstract class ParameterNode<P,S,B> extends StemNode<S,B> implements IOptionalNode<S,B>, ArgumentTypeSource<P> {

    public static final String PARAMETER_INNER_NAME_SPLIT = "￥";

    protected final @Nonnull String name;
    protected final @Nonnull OptionalMode optionalMode;

    protected final @Nullable String localizedName;
    protected final @Nullable String comment;

    protected @Nullable DefaultParser<P,? super S> defaultParser;
    protected @Nullable Suggestor<P,? super S,? super B> suggestProvider;
    protected @Nullable Decorator<P,? super S> decorator;

    protected CommandBranch currentBranch;

    protected ParameterNode(@Nonnull final String name,
                            @Nonnull final OptionalMode optionalMode,
                            @Nullable final ICommandNode<? super S,? super B> child,
                            @Nullable final String localizedName,
                            @Nullable final String comment) {
        super(child);
        this.optionalMode = optionalMode;
        this.name = Objects.requireNonNull(name);
        this.localizedName = localizedName;
        this.comment = comment;
    }

    /*
     * ------------------
     *       核心区
     * ------------------
     */

    @Override
    public final void execute(@Nonnull final InputReader<? extends S> input,
                        @Nonnull final ExecuteContext<? extends S> context) throws NickelException {
        if(childNode == null) return;
        resolve(input,context);
        context.enter(this.childNode);
    }

    @Nullable
    @Override
    public final Suggestion suggest(@Nonnull final InputReader<? extends S> input,
                                    @Nonnull final SuggestContext<? extends S,? extends B> context) throws NickelException {
        switch (optionalMode){
            case OPTIONAL:
            case REQUIRED: return suggestSelf(input, context);
            default:{
                final @Nonnull ClaimResult result = accept(input);
                switch (result){
                    case NO: return suggestChild(context);
                    case YES: return suggestSelf(input, context);
                    default: return suggestEither(input, context);
                }
            }
        }
    }

    @Nullable
    private Suggestion suggestSelf(@Nonnull final InputReader<? extends S> input,
                                   @Nonnull final SuggestContext<? extends S,? extends B> context) throws NickelException{
        input.skipWhitespaces();
        final int begin = input.getCursor();
        if(!input.canRead()) {
            if(suggestProvider!=null) return new Suggestion(this, suggestProvider.provide(this,input,begin,context));
            else return new Suggestion(this, Collections.emptyList());
        }

        try {
            scan(input);
        } catch (final @Nonnull NickelScanEOFSignal ignored) {}
        if(input.canRead()) return suggestChild(context); //存在之后的节点内容

        input.setCursor(begin);
        if(suggestProvider != null) return new Suggestion(this,suggestProvider.provide(this, input, begin, context));
        else return new Suggestion(this, Collections.emptyList());
    }

    @Nullable
    private Suggestion suggestChild(@Nonnull final SuggestContext<? extends S,? extends B> context) throws NickelException{
        return this.childNode != null ? context.enter(childNode):null;
    }

    @Nullable
    private Suggestion suggestEither(@Nonnull final InputReader<? extends S> input,
                                     @Nonnull final SuggestContext<? extends S,? extends B> context) throws NickelException{
        final int cur = input.getCursor();
        final @Nullable Suggestion considerSelf;
        try {
            considerSelf = suggestSelf(input, context);
        }finally {
            input.setCursor(cur);
        }
        final @Nullable Suggestion withoutSelf = suggestChild(context);
        if(considerSelf == null && withoutSelf == null) return null;
        else if(considerSelf == null) return withoutSelf;
        else if(withoutSelf == null) return considerSelf;
        return new Suggestion(this, Stream.concat(considerSelf.getSuggestions().stream(), withoutSelf.getSuggestions().stream())
                .distinct()
                .sorted()
                .collect(Collectors.toList()));
    }

    /**
     * 路由决策
     * @param input 当前命令的输入。
     * @return 见 {@link ClaimResult}
     * @see SplitNode
     */
    @Nonnull
    @Override
    public final ClaimResult claim(@Nonnull final InputReader<? extends S> input) {
        input.skipWhitespaces();
        switch (optionalMode){
            case OPTIONAL: return ClaimResult.YES;
            case REQUIRED: {
                if(!input.canRead()) return ClaimResult.UNKNOWN;
                return recognise(input);
            }
            default: { //可跳过
                final @Nonnull ClaimResult result = recognise(input);
                if(result == ClaimResult.YES) return result;
                if(this.childNode == null) return ClaimResult.YES; //相当于只有 <>
                else return this.childNode.claim(input);
            }
        }
    }

    @Nonnull
    protected final ClaimResult accept(@Nonnull final InputReader<? extends S> input) {
        final int cur = input.getCursor();
        try {
            switch (optionalMode){
                case REQUIRED: return ClaimResult.YES;
                case OPTIONAL:{
                    input.skipWhitespaces();
                    return input.canRead()? ClaimResult.YES:ClaimResult.NO;
                } default: return this.recognise(input);
            }
        }finally {
            input.setCursor(cur);
        }
    }

    protected final void resolve(@Nonnull final InputReader<? extends S> input,
                                 @Nonnull final ExecuteContext<? extends S> context) throws NickelException{
        final @Nonnull P parsedArg;
        final @Nonnull ClaimResult result = accept(input);

        switch (result){
            case UNKNOWN:
            case NO:if(defaultParser!=null){
                parsedArg = defaultParser.parser(this, context);
                bind(parsedArg, context);
                break;
            }else throw new NickelCommandException(currentBranch).withSource(this)
                    .withAppendix(translation("nickel.command.parameter.base.default_not_found"));
            case MAYBE:
            case YES:
            default:{
                input.skipWhitespaces();
                if(!input.canRead()) throw new NickelSyntaxException(currentBranch, this)
                        .withAppendix(() -> translation("nickel.command.parameter.smart.checker1"));
                parsedArg = parse(input);
                bind(parsedArg, context);
                break;
            }
        }
    }

    protected final void bind(final @Nonnull P parsedArgument,
                              final @Nonnull ExecuteContext<? extends S> context) throws NickelException {
        context.put(name,decorator==null?parsedArgument:decorator.decorate(parsedArgument,context));
    }

    @Nonnull
    @Override
    public final CommandBranch branch() {
        this.currentBranch = super.branch();
        currentBranch.concat(ParameterNeume.of(this));
        return currentBranch;
    }

    /*
     * ------------------
     *       实现区
     * ------------------
     */

    /**
     * 基于输入的内容解析参数
     * @param input 输入内容
     * @return 解析好的参数
     * @throws NickelException 解析出错时抛出
     */
    @Nonnull
    public abstract P parse(@Nonnull final InputReader<? extends S> input) throws NickelException;

    /**
     * 检查输入的内容并确定自己的范围
     * @param input 输入内容
     * @throws NickelException 语法错误时抛出
     * @throws NickelScanEOFSignal 参数未完成输入时抛出 {@link NickelScanEOFSignal}
     */
    public abstract void scan(@Nonnull final InputReader<? extends S> input) throws NickelException, NickelScanEOFSignal;

    /**
     * 负责在必选和可跳过模式下认领，不用重置游标
     * @param input 当前命令的输入。
     * @return 见 {@link ClaimResult}
     * @see SplitNode
     */
    @Nonnull
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        try {
            this.scan(input);
        }catch (final NickelException ignore){
            return ClaimResult.NO;
        } catch (final NickelScanEOFSignal e) {
            return ClaimResult.MAYBE;
        }
        return input.canRead()? ClaimResult.YES: ClaimResult.MAYBE;
    }

    /**
     * 序列化给定的参数值为可以被 {@link #parse(InputReader)} 和 {@link #scan(InputReader)} 正确解析的字符串
     * 主要用于 {@link moe.qingu.nickel.command.suggestor.SerialiseSuggestor}
     * 这是一个用于改善构建命令体验的功能，不实现也没关系
     * @param p 一个输入的解析好的参数
     * @return 一个应当能够被正确解析的字符串
     */
    @Nonnull
    public String serialise(@Nonnull final P p){
        return p.toString();
    }

    /*
     * ------------------
     *       文档区
     * ------------------
     */

    /**
     * 获取参数的详细类型，如果 {@link P} 是一个含泛型参数，最好覆盖这玩意
     * 可以使用 {@link com.google.common.reflect.TypeToken}
     * @return 参数的详细类型
     */
    @SuppressWarnings("UnstableApiUsage")
    @Nonnull
    public Type getType(){
        return getTypeClass();
    }

    /**
     * 获取参数的基本类型，也就是 {@link P#getClass()}
     * 如果有泛型可能需要用强转
     * @return 参数的类型
     */
    @Nonnull
    public abstract Class<P> getTypeClass();

    /**
     * 获取参数的类型的本地化键名，不覆盖的话就会根据 {@link #getType()} 直接使用参数的基本名称
     * @return 类型的本地化键名
     */
    @Nonnull
    public String getTypeTranslationKey(){
        final Type type = getType();
        if(type instanceof Class<?>){
            return ((Class<?>) type).getSimpleName();
        }else return type.getTypeName();
    }

    @Nonnull
    @Override
    public final TextBuilder<?> getDocument(){
        final @Nonnull TextBuilder<?> document = IDocumentaryNode.formatAsParameter(
                translation(this.getTranslationKey()),
                translation(this.getTypeTranslationKey()),
                optionalMode);
        final @Nullable TextBuilder<?> hover = getHoverDocument();
        if(hover != null) document.hoverTo(HoverEvents.SHOW_TEXT).content(hover);
        return document;
    }

    @Nullable
    public TextBuilder<?> getHoverDocument(){
        return comment == null? null: translation(comment);
    }

    /*
     * ---------------------------
     *
     *    Getter And Setter
     *
     * ---------------------------
     */

    public final void setDefaultParser(@Nullable final DefaultParser<P,? super S> defaultParser) {
        this.defaultParser = defaultParser;
    }

    public final void setSuggestProvider(@Nullable final Suggestor<P,? super S,? super B> suggestProvider) {
        this.suggestProvider = suggestProvider;
    }

    public final void setDecorator(@Nullable final Decorator<P, ? super S> decorator) {
        this.decorator = decorator;
    }

    @Nonnull
    public final String getName() {
        return name;
    }

    @Nonnull
    public final String getTranslationKey(){
        return localizedName==null?name:localizedName;
    }

    @Nonnull
    public final CommandBranch getCurrentBranch() {
        return currentBranch;
    }

    @Override
    @Nonnull
    public final OptionalMode getOptionalMode() {
        return optionalMode;
    }

    @Override
    public final boolean isRouter() {
        return false;
    }

    /*
     * ------------------
     *       Tools
     * ------------------
     */

    @Nonnull
    public static String getInnerParameterName(@Nonnull final String parent, @Nonnull final String child){
        if(child.contains(PARAMETER_INNER_NAME_SPLIT)) throw new IllegalArgumentException(child);
        return parent+PARAMETER_INNER_NAME_SPLIT+child;
    }

    @FunctionalInterface
    public interface DefaultParser<T,S>{
        T parser(@Nonnull final ParameterNode<T,?,?> node,
                 @Nonnull final ExecuteContext<? extends S> context) throws NickelException;
    }
}
