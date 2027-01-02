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

import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.claim.Claimer;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.mc.command.exception.NickelRawMCException;
import moe.qingu.nickel.command.node.parameter.TokenizeParameterNode;
import moe.qingu.nickel.command.suggestor.TokenizeSuggestor;
import moe.qingu.nickel.command.suggestor.Suggestor;
import moe.qingu.nickel.reader.InputReader;
import moe.qingu.nickel.util.ResourceLocations;
import net.minecraft.block.Block;
import net.minecraft.block.properties.IProperty;
import net.minecraft.block.state.IBlockState;
import net.minecraft.command.CommandBase;
import net.minecraft.command.CommandException;
import net.minecraft.init.Blocks;
import net.minecraft.util.ResourceLocation;
import moe.qingu.nickel.command.context.CommandContext;
import moe.qingu.nickel.command.exception.syntax.NickelSyntaxException;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.util.*;
import java.util.stream.Collectors;

import static moe.qingu.nickel.text.Texts.translation;

/**
 * @author QiguaiAAAA
 */
public class BlockStateNode<S,B> extends TokenizeParameterNode.Single<IBlockState,S,B> {
    public static final Suggestor<IBlockState,Object,Object> FULL_SUGGESTOR =
            TokenizeSuggestor.of((arg, context) -> {
        if(arg.isEmpty()) return BlockSelectorNode.DEFAULT_SUGGESTOR.getData();
        if(arg.endsWith("[")){
            final String blockName = arg.substring(0,arg.length()-1);
            final Block block = Block.REGISTRY.getObject(new ResourceLocation(blockName));
            if(block == Blocks.AIR) return null;
            final List<String> suggests = block.getBlockState().getProperties().stream()
                    .map(property -> arg+property.getName()+"=")
                    .collect(Collectors.toList());
            suggests.add(arg+"default]");
            return suggests;
        }else if(arg.endsWith("]")){
            return Collections.emptyList();
        }else if(arg.endsWith("[default")){
            return Collections.singletonList(arg+"]");
        }else if(arg.contains("[")){
            return suggestProperties(arg);
        }else if(Block.REGISTRY.containsKey(new ResourceLocation(arg))){
            final List<String> suggests = Block.REGISTRY.getKeys().stream().map(Objects::toString).collect(Collectors.toList());
            suggests.add(arg+"[");
            return suggests;
        }
        return BlockSelectorNode.DEFAULT_SUGGESTOR.getData();
    });

    public static final Claimer<Object> DEFAULT_CLAIMER = ResourceLocations.CLAIM_RESOURCE_LOCATION_PRE.then(
            input -> input.canRead()? input.read() == '[' ? ClaimResult.YES : ClaimResult.NO: ClaimResult.MAYBE
    );

    public BlockStateNode(@Nonnull final String name,
                          @Nonnull final OptionalMode optional,
                          @Nullable final ICommandNode<? super S,? super B> child,
                          @Nullable final String localizedName,
                          @Nullable final String comment) {
        super(name, optional, child, localizedName, comment);
        setSuggestProvider(FULL_SUGGESTOR);
    }

    @Nonnull
    @Override
    public Class<IBlockState> getTypeClass() {
        return IBlockState.class;
    }

    @Nonnull
    @Override
    public String getTypeTranslationKey() {
        return "nickel.command.parameter.minecraft.block_state";
    }

    @Nonnull
    @Override
    public IBlockState parse(@Nonnull final String arg,
                             @Nonnull final CommandContext<? extends S> context) throws NickelException {
        if(arg.endsWith("[")) throw new NickelSyntaxException(currentBranch,this).withAppendix(translation("nickel.command.parameter.block_state.invalid_end", arg));
        final String[] split = arg.split("\\[",2);
        if(split.length == 0) throw new NickelSyntaxException(currentBranch,this);
        if(split.length == 1) return BlockSelectorNode.getBlockFromID(currentBranch, this, new ResourceLocation(arg)).getDefaultState();
        if(!split[1].endsWith("]")) throw new NickelSyntaxException(currentBranch,this).withAppendix(translation("nickel.command.parameter.block_state.invalid_end", arg));
        try{
            return CommandBase.convertArgToBlockState(BlockSelectorNode.getBlockFromID(currentBranch, this, new ResourceLocation(split[0])),split[1].substring(0,split[1].length()-1));
        } catch (final CommandException e) {
            throw new NickelRawMCException(e);
        }
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull InputReader<? extends S> input) {
        return DEFAULT_CLAIMER.judge(input);
    }

    @Nullable
    protected static List<String> suggestProperties(final @Nonnull String input){
        final String[] split = input.split("\\[",2);
        final Block block = Block.REGISTRY.getObject(new ResourceLocation(split[0]));
        if(block == Blocks.AIR) return null;
        final String[] states = split[1].split(",");
        if(input.endsWith(",")){
            final Set<String> inputProperties = new HashSet<>();
            for(final String s:states){
                final String[] propertyPair = s.split("=",2);
                inputProperties.add(propertyPair[0]);
            }
            return block.getBlockState().getProperties().stream()
                    .filter(property -> !inputProperties.contains(property.getName()))
                    .map(property -> input+property.getName()+"=")
                    .collect(Collectors.toList());
        }else if(!states[states.length-1].contains("=")){
            final Set<String> inputProperties = new HashSet<>();
            for(int i=0;i<states.length-1;i++){
                final String[] propertyPair = states[i].split("=",2);
                inputProperties.add(propertyPair[0]);
            }
            final int curPropertyBegin = input.contains(",")?input.lastIndexOf(",")+1:input.lastIndexOf("[");
            final String baseInput = input.substring(0,curPropertyBegin);
            final String curInputProperty = input.substring(curPropertyBegin);
            final List<String> suggests = block.getBlockState().getProperties().stream()
                    .filter(property -> !inputProperties.contains(property.getName()))
                    .map(property -> baseInput+property.getName()+"=")
                    .collect(Collectors.toList());
            if(block.getBlockState().getProperty(curInputProperty) != null){
                suggests.add(input+"=");
            }
            return suggests;
        }else {
            final String[] propertyPair = states[states.length-1].split("=",2);
            final IProperty<?> property = block.getBlockState().getProperty(propertyPair[0]);
            if(property==null) return null;
            final String baseInput = propertyPair.length>1?input.substring(0,input.length()-propertyPair[1].length()):input;
            final List<String> suggests = property.getAllowedValues().stream()
                    .sorted()
                    .map(value -> baseInput+value.toString())
                    .collect(Collectors.toList());
            if(propertyPair.length>1 && property.getAllowedValues().stream().map(Objects::toString).collect(Collectors.toSet()).contains(propertyPair[1])){
                suggests.add(input+"]");
                suggests.add(input+",");
            }
            return suggests;
        }
    }
}
