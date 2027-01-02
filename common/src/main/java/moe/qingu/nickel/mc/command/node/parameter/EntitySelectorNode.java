/*
 * Copyright 2026 QGMoe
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
 * 版权所有 2026 QGMoe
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

package moe.qingu.nickel.mc.command.node.parameter;

import com.google.common.reflect.TypeToken;
import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.mc.command.exception.NickelRawMCException;
import moe.qingu.nickel.command.node.parameter.TokenizeParameterNode;
import moe.qingu.nickel.mc.command.source.McServerCommandSource;
import moe.qingu.nickel.command.suggestor.DirectSuggestor;
import moe.qingu.nickel.reader.InputReader;
import net.minecraft.command.CommandException;
import net.minecraft.command.EntitySelector;
import net.minecraft.entity.Entity;
import moe.qingu.nickel.command.context.CommandContext;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.lang.reflect.Type;
import java.util.*;

/**
 * @author QiguaiAAAA
 */
public class EntitySelectorNode<S extends McServerCommandSource, B> extends TokenizeParameterNode.Single<List<Entity>,S,B> {

    public static final DefaultParser<List<Entity>, McServerCommandSource> DEFAULT_PARSER =
            (node, context) ->
                    Collections.singletonList(context.source.getSenderAsPlayer());
    public static final DirectSuggestor<List<Entity>, McServerCommandSource, Object> DEFAULT_SUGGESTOR =
            ((args, context) ->
            Arrays.asList("@s", "@a", "@p", "@r", "@e", context.source.getSender().getName()));

    @SuppressWarnings("UnstableApiUsage")
    protected static final TypeToken<List<Entity>> Token = new TypeToken<List<Entity>>() {};

    protected final boolean allowPlayerName;
    protected final boolean allowUUID;
    protected final @Nonnull Class<? extends Entity> matchTarget;
    protected boolean requireSingleEntity = false;

    public EntitySelectorNode(@Nonnull final String name,
                              @Nonnull final Class<? extends Entity> target,
                              final boolean allowPlayerName,
                              final boolean allowUUID,
                              @Nonnull final OptionalMode optional,
                              @Nullable final ICommandNode<? super S,? super B> child,
                              @Nullable final String localizedName,
                              @Nullable final String comment) {
        super(name, optional, child, localizedName, comment);
        this.matchTarget = target;
        this.allowPlayerName = allowPlayerName;
        this.allowUUID = allowUUID;
        setDefaultParser(DEFAULT_PARSER);
        setSuggestProvider(DEFAULT_SUGGESTOR);
    }

    public void setRequireSingleEntity(final boolean requireSingleEntity) {
        this.requireSingleEntity = requireSingleEntity;
    }

    @Nonnull
    @Override
    @SuppressWarnings("UnstableApiUsage")
    public Type getType() {
        return Token.getType();
    }

    @Nonnull
    @Override
    @SuppressWarnings("unchecked")
    public Class<List<Entity>> getTypeClass() {
        return (Class<List<Entity>>) (Class<?>) List.class;
    }

    @Nonnull
    @Override
    public String getTypeTranslationKey() {
        return "nickel.command.parameter.minecraft.entity_selector";
    }

    @Nonnull
    @Override
    public List<Entity> parse(@Nonnull final String arg, @Nonnull final CommandContext<? extends S> context) throws NickelException {
        try {
            if(requireSingleEntity)
                return Collections.singletonList(EntitySelector.matchOneEntity(context.source.getSender(), arg, matchTarget));
            return EntitySelector.matchEntities(context.source.getSender(),arg,matchTarget);
        }catch (final @Nonnull CommandException e){
            throw new NickelRawMCException(e); //todo
        }
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        if(allowPlayerName) return ClaimResult.YES;

        final int cp = input.read();
        if(cp == '@') return ClaimResult.YES;
        if(allowUUID) return ClaimResult.YES;
        else return ClaimResult.NO;
    }
}
